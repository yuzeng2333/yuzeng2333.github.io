# Yu Zeng's website

Personal website, blog, and book workspace published at <https://yuzeng2333.github.io> with GitHub Pages and Jekyll.

## Write a blog post

1. Create a file in `_posts` named `YYYY-MM-DD-short-title.md`.
2. Start it with:

   ```yaml
   ---
   title: Your post title
   category: Notes
   description: One-sentence summary for search engines.
   reading_time: 5
   ---
   ```

3. Write the post in Markdown below the second `---`.
4. Add `<!--more-->` after the introductory paragraph to control the homepage excerpt.
5. Commit the file. GitHub Pages publishes it automatically.

## Start a book

Create a directory under `books`, for example `books/my-book/`. Add an `index.md` landing page plus one Markdown file per chapter. Link the book from `books/index.html`.

## Important files

- `_config.yml`: site title, links, and publishing settings
- `_layouts/`: shared page and post layouts
- `_posts/`: blog posts
- `assets/css/site.css`: visual design
- `legacy-homepage.html`: archived previous homepage

GitHub Pages builds the site whenever changes are pushed to the `master` branch.
